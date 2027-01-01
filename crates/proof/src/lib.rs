//! Untrusted construction of L0 proof certificates. No solver dependency.
pub mod builder;
pub mod ir;
mod linear;
mod order;
pub use order::prove_order_cert;
pub mod relocate;
pub use builder::{CertBuilder, prove_equality_cert};
mod roots;
pub use roots::{lift_roots, lift_roots_with};
pub mod facts;
pub mod ideal;
pub use facts::{DomainObligation, Sign};

pub mod branches;
pub mod series;
