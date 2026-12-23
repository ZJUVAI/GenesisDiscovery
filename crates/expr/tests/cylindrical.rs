//! Compare the complete sign table against independently known rational roots.
use expr::{
    Poly, PolyLimits,
    cad::{Cells, decompose},
};
use proptest::prelude::*;
use std::collections::BTreeSet;
proptest! {
    #![proptest_config(ProptestConfig::with_cases(384))]
    #[test]
    fn signed_products(input in prop::collection::vec((-2i32..=2,prop::collection::vec(-6i32..=6,0..=3)),1..=3)){
        let mut roots=BTreeSet::new();
        let mut polys=vec![];
        let l=PolyLimits::default();
        for (scale,factors) in &input{
            let mut p=Poly::from_i64(i64::from(*scale));
            for r in factors{
                if *scale!=0 {roots.insert(*r);}
                let f=Poly::var("x").sub(&Poly::from_i64(i64::from(*r)),l)?;
                p=p.mul(&f,l)?;
            }
            polys.push(p);
        }
        let roots:Vec<_>=roots.into_iter().collect();
        // Twice each sample keeps all evaluations integral.
        let mut points=vec![-16];
        for (i,r) in roots.iter().enumerate(){
            points.push(2*r);
            points.push(r+roots.get(i+1).copied().unwrap_or(9));
        }
        let expected=Cells::Stack(points.into_iter().map(|x|{
            Cells::Point(input.iter().map(|(c,fs)|fs.iter().fold(*c,|a,r|a*(x-2*r)).signum() as i8).collect())
        }).collect());
        prop_assert_eq!(decompose(&["x".into()],&polys),Some(expected))
    }
}
