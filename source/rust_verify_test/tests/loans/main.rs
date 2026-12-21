//! Tests for the experimental loan checker (`--check-loans`) and for loan effects carried
//! through function pointers. See README.md in this directory.

#![feature(rustc_private)]
#[macro_use]
#[path = "../common/mod.rs"]
mod common;

mod harness;

mod acceptance;
mod composed;
mod cross_crate;
mod dropped_bounds;
mod gallery;
mod interactions;
mod known_gaps;
mod modular;
mod rules;
mod reference_values;
mod clauses;
