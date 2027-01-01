use discover::generalize::moments::attempt;
use std::io::{self, BufRead};
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        let v = attempt(serde_json::from_str(&line?)?);
        println!("{}", serde_json::to_string(&v)?);
    }
    Ok(())
}
