#include <lean/lean.h>
#include <sqlite3.h>
#include <stdlib.h>
#include <string.h>

static lean_external_class *g_sqlite_conn_class = NULL;
static lean_external_class *g_sqlite_stmt_class = NULL;

typedef struct {
  sqlite3 *db;
} codd_sqlite_conn;

typedef struct {
  sqlite3_stmt *stmt;
  sqlite3 *db;
} codd_sqlite_stmt;

static void codd_sqlite_conn_finalize(void *ptr) {
  codd_sqlite_conn *c = (codd_sqlite_conn *)ptr;
  if (c) {
    if (c->db) {
      sqlite3_close(c->db);
      c->db = NULL;
    }
    free(c);
  }
}

static void codd_sqlite_stmt_finalize(void *ptr) {
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)ptr;
  if (s) {
    if (s->stmt) {
      sqlite3_finalize(s->stmt);
      s->stmt = NULL;
    }
    free(s);
  }
}

static void codd_noop_foreach(void *ptr, b_lean_obj_arg f) {
  (void)ptr;
  (void)f;
}

static void ensure_classes(void) {
  if (!g_sqlite_conn_class) {
    g_sqlite_conn_class = lean_register_external_class(codd_sqlite_conn_finalize, codd_noop_foreach);
  }
  if (!g_sqlite_stmt_class) {
    g_sqlite_stmt_class = lean_register_external_class(codd_sqlite_stmt_finalize, codd_noop_foreach);
  }
}

LEAN_EXPORT lean_obj_res codd_sqlite_open(b_lean_obj_arg path_obj, lean_obj_arg world) {
  (void)world;
  ensure_classes();
  const char *path = lean_string_cstr(path_obj);
  sqlite3 *db = NULL;
  int rc = sqlite3_open(path, &db);
  if (rc != SQLITE_OK) {
    const char *msg = db ? sqlite3_errmsg(db) : "sqlite3_open failed";
    lean_obj_res err = lean_mk_io_user_error(lean_mk_string(msg));
    if (db) sqlite3_close(db);
    return lean_io_result_mk_error(err);
  }
  sqlite3_extended_result_codes(db, 1);
  codd_sqlite_conn *c = (codd_sqlite_conn *)malloc(sizeof(codd_sqlite_conn));
  c->db = db;
  return lean_io_result_mk_ok(lean_alloc_external(g_sqlite_conn_class, c));
}

LEAN_EXPORT lean_obj_res codd_sqlite_close(b_lean_obj_arg conn_obj, lean_obj_arg world) {
  (void)world;
  codd_sqlite_conn *c = (codd_sqlite_conn *)lean_get_external_data(conn_obj);
  if (c && c->db) {
    sqlite3_close(c->db);
    c->db = NULL;
  }
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res codd_sqlite_last_errcode(b_lean_obj_arg conn_obj, lean_obj_arg world) {
  (void)world;
  codd_sqlite_conn *c = (codd_sqlite_conn *)lean_get_external_data(conn_obj);
  uint32_t code = (c && c->db) ? (uint32_t)sqlite3_extended_errcode(c->db) : 0;
  return lean_io_result_mk_ok(lean_box_uint32(code));
}

LEAN_EXPORT lean_obj_res codd_sqlite_last_errmsg(b_lean_obj_arg conn_obj, lean_obj_arg world) {
  (void)world;
  codd_sqlite_conn *c = (codd_sqlite_conn *)lean_get_external_data(conn_obj);
  const char *msg = (c && c->db) ? sqlite3_errmsg(c->db) : "connection closed";
  return lean_io_result_mk_ok(lean_mk_string(msg));
}

LEAN_EXPORT lean_obj_res codd_sqlite_changes(b_lean_obj_arg conn_obj, lean_obj_arg world) {
  (void)world;
  codd_sqlite_conn *c = (codd_sqlite_conn *)lean_get_external_data(conn_obj);
  int n = (c && c->db) ? sqlite3_changes(c->db) : 0;
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)(n < 0 ? 0 : n)));
}

LEAN_EXPORT lean_obj_res codd_sqlite_prepare(b_lean_obj_arg conn_obj, b_lean_obj_arg sql_obj, lean_obj_arg world) {
  (void)world;
  ensure_classes();
  codd_sqlite_conn *c = (codd_sqlite_conn *)lean_get_external_data(conn_obj);
  if (!c || !c->db) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("SQLite connection is closed")));
  }
  const char *sql = lean_string_cstr(sql_obj);
  sqlite3_stmt *stmt = NULL;
  int rc = sqlite3_prepare_v2(c->db, sql, -1, &stmt, NULL);
  if (rc != SQLITE_OK) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(sqlite3_errmsg(c->db))));
  }
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)malloc(sizeof(codd_sqlite_stmt));
  s->stmt = stmt;
  s->db = c->db;
  return lean_io_result_mk_ok(lean_alloc_external(g_sqlite_stmt_class, s));
}

LEAN_EXPORT lean_obj_res codd_sqlite_finalize(b_lean_obj_arg stmt_obj, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  if (s && s->stmt) {
    sqlite3_finalize(s->stmt);
    s->stmt = NULL;
  }
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res codd_sqlite_bind_int64(b_lean_obj_arg stmt_obj, uint32_t idx, int64_t val, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  int rc = sqlite3_bind_int64(s->stmt, (int)idx, (sqlite3_int64)val);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)rc));
}

LEAN_EXPORT lean_obj_res codd_sqlite_bind_double(b_lean_obj_arg stmt_obj, uint32_t idx, double val, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  int rc = sqlite3_bind_double(s->stmt, (int)idx, val);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)rc));
}

LEAN_EXPORT lean_obj_res codd_sqlite_bind_text(b_lean_obj_arg stmt_obj, b_lean_obj_arg val_obj, uint32_t idx, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  const char *str = lean_string_cstr(val_obj);
  size_t len = lean_string_size(val_obj) - 1;
  int rc = sqlite3_bind_text(s->stmt, (int)idx, str, (int)len, SQLITE_TRANSIENT);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)rc));
}

LEAN_EXPORT lean_obj_res codd_sqlite_bind_blob(b_lean_obj_arg stmt_obj, b_lean_obj_arg val_obj, uint32_t idx, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  size_t len = lean_sarray_size(val_obj);
  const uint8_t *data = lean_sarray_cptr(val_obj);
  int rc = sqlite3_bind_blob(s->stmt, (int)idx, data, (int)len, SQLITE_TRANSIENT);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)rc));
}

LEAN_EXPORT lean_obj_res codd_sqlite_bind_null(b_lean_obj_arg stmt_obj, uint32_t idx, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  int rc = sqlite3_bind_null(s->stmt, (int)idx);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)rc));
}

LEAN_EXPORT lean_obj_res codd_sqlite_step(b_lean_obj_arg stmt_obj, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  int rc = sqlite3_step(s->stmt);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)rc));
}

LEAN_EXPORT lean_obj_res codd_sqlite_col_count(b_lean_obj_arg stmt_obj, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  int n = sqlite3_column_count(s->stmt);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)(n < 0 ? 0 : n)));
}

LEAN_EXPORT lean_obj_res codd_sqlite_col_type(b_lean_obj_arg stmt_obj, uint32_t idx, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  int t = sqlite3_column_type(s->stmt, (int)idx);
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)t));
}

LEAN_EXPORT lean_obj_res codd_sqlite_col_int64(b_lean_obj_arg stmt_obj, uint32_t idx, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  int64_t v = (int64_t)sqlite3_column_int64(s->stmt, (int)idx);
  return lean_io_result_mk_ok(lean_box_uint64((uint64_t)v));
}

LEAN_EXPORT lean_obj_res codd_sqlite_col_double(b_lean_obj_arg stmt_obj, uint32_t idx, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  double v = sqlite3_column_double(s->stmt, (int)idx);
  return lean_io_result_mk_ok(lean_box_float(v));
}

LEAN_EXPORT lean_obj_res codd_sqlite_col_text(b_lean_obj_arg stmt_obj, uint32_t idx, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  const unsigned char *txt = sqlite3_column_text(s->stmt, (int)idx);
  int len = sqlite3_column_bytes(s->stmt, (int)idx);
  if (!txt) return lean_io_result_mk_ok(lean_mk_string(""));
  return lean_io_result_mk_ok(lean_mk_string_from_bytes((const char *)txt, (size_t)len));
}

LEAN_EXPORT lean_obj_res codd_sqlite_col_blob(b_lean_obj_arg stmt_obj, uint32_t idx, lean_obj_arg world) {
  (void)world;
  codd_sqlite_stmt *s = (codd_sqlite_stmt *)lean_get_external_data(stmt_obj);
  const void *data = sqlite3_column_blob(s->stmt, (int)idx);
  int len = sqlite3_column_bytes(s->stmt, (int)idx);
  lean_obj_res arr = lean_alloc_sarray(1, (size_t)len, (size_t)len);
  if (data && len > 0) {
    memcpy(lean_sarray_cptr(arr), data, (size_t)len);
  }
  return lean_io_result_mk_ok(arr);
}
