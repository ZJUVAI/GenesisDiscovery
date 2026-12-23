//! Generate hostile DAGs for a fixed false sequent. No proof may be accepted.
use expr::{
    Expr, RelOp,
    logic::{Formula as F, Statement},
};
use proptest::prelude::*;
use verify::logic::{Certificate, Node, Rule};

fn claim() -> Statement {
    Statement {
        variables: vec![],
        assumptions: vec![],
        goal: F::atom(Expr::int(0), RelOp::Gt, Expr::int(1)),
    }
}
proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]
    #[test]
    fn hostile_references(nodes in prop::collection::vec((0u8..12,0usize..20,prop::collection::vec(0usize..20,0..4)),0..20)){
        let c=Certificate{version:Certificate::VERSION,nodes:nodes.into_iter().map(|(r,i,children)|{
            let rule=match r{
                0=>Rule::Truth,1=>Rule::Assume(i),2=>Rule::Cut(F::False),
                3=>Rule::Have(vec![F::False]),4=>Rule::Abort(i),5=>Rule::Pair,
                6=>Rule::Intro,7=>Rule::Cases(i),8=>Rule::Induct(format!("v{i}")),
                9=>Rule::Restrict(vec![]),10=>Rule::Real,
                _=>Rule::Apply(i)
            };Node{rule,children}
        }).collect()};
        prop_assert!(c.check(&claim()).is_none());
    }
    #[test]
    fn serialized_mutations(changes in prop::collection::vec((any::<usize>(),any::<u8>()),1..16)){
        let c=Certificate{version:Certificate::VERSION,nodes:vec![Node{rule:Rule::Truth,children:vec![]}]};
        let mut bytes=serde_json::to_vec(&c)?;
        let n=bytes.len();
        for (at,b) in changes{bytes[at%n]^=b}
        if let Ok(c)=serde_json::from_slice::<Certificate>(&bytes){prop_assert!(c.check(&claim()).is_none());}
    }
}
