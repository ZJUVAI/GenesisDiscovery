use std::io::{self, BufRead};
use verify::finite_sum::moments::Transition;
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let valid = serde_json::from_str::<(usize, Transition)>(&line?)
            .is_ok_and(|(a, t)| t.check(a).is_some());
        println!("{valid}");
    }
    Ok(())
}
