use std::io::{self, BufRead};
use verify::finite_sum::{Family, weighted::check};
fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let valid = serde_json::from_str::<([u32; 3], Family)>(&line?)
            .is_ok_and(|(g, f)| check(g, &f).is_some());
        println!("{valid}");
    }
    Ok(())
}
