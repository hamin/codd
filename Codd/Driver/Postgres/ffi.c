#include <lean/lean.h>
#include <libpq-fe.h>
#include <stdlib.h>
#include <string.h>

static lean_external_class *g_pg_conn_class = NULL;
static lean_external_class *g_pg_res_class  = NULL;

typedef struct {
  PGconn *conn;
} codd_pg_conn;

typedef struct {
  PGresult *res;
} codd_pg_res;

static void codd_pg_conn_finalize(void *ptr) {
  codd_pg_conn *c = (codd_pg_conn *)ptr;
  if (c) {
    if (c->conn) {
      PQfinish(c->conn);
      c->conn = NULL;
    }
    free(c);
  }
}

static void codd_pg_res_finalize(void *ptr) {
  codd_pg_res *r = (codd_pg_res *)ptr;
  if (r) {
    if (r->res) {
      PQclear(r->res);
      r->res = NULL;
    }
    free(r);
  }
}

static void codd_pg_noop_foreach(void *ptr, b_lean_obj_arg f) {
  (void)ptr;
  (void)f;
}

static void ensure_pg_classes(void) {
  if (!g_pg_conn_class) {
    g_pg_conn_class = lean_register_external_class(codd_pg_conn_finalize, codd_pg_noop_foreach);
  }
  if (!g_pg_res_class) {
    g_pg_res_class = lean_register_external_class(codd_pg_res_finalize, codd_pg_noop_foreach);
  }
}

LEAN_EXPORT lean_obj_res codd_pg_connect(b_lean_obj_arg conninfo_obj, lean_obj_arg world) {
  (void)world;
  ensure_pg_classes();
  const char *conninfo = lean_string_cstr(conninfo_obj);
  PGconn *conn = PQconnectdb(conninfo);
  if (!conn || PQstatus(conn) != CONNECTION_OK) {
    const char *msg = conn ? PQerrorMessage(conn) : "PQconnectdb returned NULL";
    lean_obj_res err = lean_mk_io_user_error(lean_mk_string(msg));
    if (conn) PQfinish(conn);
    return lean_io_result_mk_error(err);
  }
  codd_pg_conn *c = (codd_pg_conn *)malloc(sizeof(codd_pg_conn));
  c->conn = conn;
  return lean_io_result_mk_ok(lean_alloc_external(g_pg_conn_class, c));
}

LEAN_EXPORT lean_obj_res codd_pg_close(b_lean_obj_arg conn_obj, lean_obj_arg world) {
  (void)world;
  codd_pg_conn *c = (codd_pg_conn *)lean_get_external_data(conn_obj);
  if (c && c->conn) {
    PQfinish(c->conn);
    c->conn = NULL;
  }
  return lean_io_result_mk_ok(lean_box(0));
}

/*
 * Executes parameterized SQL using parallel primitive arrays:
 * - oids: Array UInt32
 * - isNulls: Array UInt8 (1 = NULL, 0 = non-NULL)
 * - vals: Array String (text-encoded parameter values)
 */
LEAN_EXPORT lean_obj_res codd_pg_exec_params(
    b_lean_obj_arg conn_obj,
    b_lean_obj_arg sql_obj,
    b_lean_obj_arg oids_obj,
    b_lean_obj_arg is_nulls_obj,
    b_lean_obj_arg vals_obj,
    lean_obj_arg world) {
  (void)world;
  ensure_pg_classes();
  codd_pg_conn *c = (codd_pg_conn *)lean_get_external_data(conn_obj);
  if (!c || !c->conn) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("PostgreSQL connection is closed")));
  }
  const char *sql = lean_string_cstr(sql_obj);
  size_t n = lean_array_size(vals_obj);
  Oid *paramTypes = NULL;
  const char **paramValues = NULL;
  if (n > 0) {
    paramTypes = (Oid *)calloc(n, sizeof(Oid));
    paramValues = (const char **)calloc(n, sizeof(const char *));
    for (size_t i = 0; i < n; i++) {
      uint32_t oid = lean_unbox_uint32(lean_array_get_core(oids_obj, i));
      uint8_t is_null = lean_unbox_uint32(lean_array_get_core(is_nulls_obj, i));
      paramTypes[i] = (Oid)oid;
      if (is_null) {
        paramValues[i] = NULL;
      } else {
        paramValues[i] = lean_string_cstr(lean_array_get_core(vals_obj, i));
      }
    }
  }
  PGresult *res = PQexecParams(c->conn, sql, (int)n, paramTypes, paramValues, NULL, NULL, 0);
  if (paramTypes) free(paramTypes);
  if (paramValues) free(paramValues);
  if (!res) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(PQerrorMessage(c->conn))));
  }
  codd_pg_res *r = (codd_pg_res *)malloc(sizeof(codd_pg_res));
  r->res = res;
  return lean_io_result_mk_ok(lean_alloc_external(g_pg_res_class, r));
}

LEAN_EXPORT lean_obj_res codd_pg_res_clear(b_lean_obj_arg res_obj, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  if (r && r->res) {
    PQclear(r->res);
    r->res = NULL;
  }
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res codd_pg_res_ok(b_lean_obj_arg res_obj, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  ExecStatusType st = (r && r->res) ? PQresultStatus(r->res) : PGRES_FATAL_ERROR;
  uint8_t ok = (st == PGRES_COMMAND_OK || st == PGRES_TUPLES_OK) ? 1 : 0;
  return lean_io_result_mk_ok(lean_box(ok));
}

LEAN_EXPORT lean_obj_res codd_pg_res_sqlstate(b_lean_obj_arg res_obj, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  const char *s = (r && r->res) ? PQresultErrorField(r->res, PG_DIAG_SQLSTATE) : NULL;
  return lean_io_result_mk_ok(lean_mk_string(s ? s : ""));
}

LEAN_EXPORT lean_obj_res codd_pg_res_constraint(b_lean_obj_arg res_obj, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  const char *s = (r && r->res) ? PQresultErrorField(r->res, PG_DIAG_CONSTRAINT_NAME) : NULL;
  return lean_io_result_mk_ok(lean_mk_string(s ? s : ""));
}

LEAN_EXPORT lean_obj_res codd_pg_res_errmsg(b_lean_obj_arg res_obj, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  const char *s = (r && r->res) ? PQresultErrorMessage(r->res) : "null PGresult";
  return lean_io_result_mk_ok(lean_mk_string(s ? s : ""));
}

LEAN_EXPORT lean_obj_res codd_pg_res_ntuples(b_lean_obj_arg res_obj, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  int n = (r && r->res) ? PQntuples(r->res) : 0;
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)(n < 0 ? 0 : n)));
}

LEAN_EXPORT lean_obj_res codd_pg_res_nfields(b_lean_obj_arg res_obj, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  int n = (r && r->res) ? PQnfields(r->res) : 0;
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)(n < 0 ? 0 : n)));
}

LEAN_EXPORT lean_obj_res codd_pg_res_cmd_tuples(b_lean_obj_arg res_obj, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  const char *s = (r && r->res) ? PQcmdTuples(r->res) : "";
  return lean_io_result_mk_ok(lean_mk_string(s ? s : ""));
}

LEAN_EXPORT lean_obj_res codd_pg_res_isnull(b_lean_obj_arg res_obj, uint32_t row, uint32_t col, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  uint8_t v = (r && r->res && PQgetisnull(r->res, (int)row, (int)col)) ? 1 : 0;
  return lean_io_result_mk_ok(lean_box(v));
}

LEAN_EXPORT lean_obj_res codd_pg_res_ftype(b_lean_obj_arg res_obj, uint32_t col, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  Oid oid = (r && r->res) ? PQftype(r->res, (int)col) : 0;
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)oid));
}

LEAN_EXPORT lean_obj_res codd_pg_res_getvalue(b_lean_obj_arg res_obj, uint32_t row, uint32_t col, lean_obj_arg world) {
  (void)world;
  codd_pg_res *r = (codd_pg_res *)lean_get_external_data(res_obj);
  const char *val = (r && r->res) ? PQgetvalue(r->res, (int)row, (int)col) : "";
  int len = (r && r->res) ? PQgetlength(r->res, (int)row, (int)col) : 0;
  return lean_io_result_mk_ok(lean_mk_string_from_bytes(val ? val : "", (size_t)len));
}
