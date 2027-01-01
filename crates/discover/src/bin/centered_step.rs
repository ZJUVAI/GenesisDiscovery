use discover::generalize::shifted_wz::centered::generate;
use std::io::{self, BufRead};
fn main() -> discover::Result<()> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        if std::env::args().nth(1).as_deref() == Some("coefficient") {
            let (j, n) = serde_json::from_str(&line)?;
            let value = discover::generalize::shifted_wz::centered::coefficient(j, n);
            println!("{}", serde_json::to_string(&value)?);
            continue;
        }
        if std::env::args().nth(1).as_deref() == Some("sum") {
            let (j, n) = serde_json::from_str(&line)?;
            let data = discover::generalize::shifted_wz::centered::normalized(j, n);
            println!("{}", serde_json::to_string(&data)?);
            continue;
        }
        let task = serde_json::from_str(&line)?;
        println!("{}", serde_json::to_string(&generate(&task))?);
    }
    Ok(())
}
