use std::io::{self, BufRead};
use verify::finite_sum::{Goal, Law, Proof};
fn main() -> io::Result<()> {
    let family = std::env::args().nth(1).as_deref() == Some("--family");
    for line in io::stdin().lock().lines() {
        if std::env::args().nth(1).as_deref() == Some("--transform") {
            let valid = serde_json::from_str::<(
                verify::finite_sum::transform::Source,
                verify::finite_sum::transform::Source,
                verify::finite_sum::transform::Map,
            )>(&line?)
            .is_ok_and(|(a, b, m)| verify::finite_sum::transform::check(&a, &b, m).is_some());
            println!("{valid}");
            continue;
        }
        if family {
            let valid = serde_json::from_str::<([u32; 3], verify::finite_sum::Family)>(&line?)
                .is_ok_and(|(exponents, f)| f.check(exponents).is_some());
            println!("{valid}");
            continue;
        }
        let valid = serde_json::from_str::<(Goal, Law, Proof)>(&line?)
            .is_ok_and(|(g, l, p)| g.check(&l, &p).is_some());
        println!("{valid}");
    }
    Ok(())
}
