use std::io::{self, BufRead};
use verify::shifted_wz::centered::{Step, Task};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        if std::env::args().nth(1).as_deref() == Some("combine") {
            let [zero, one] = serde_json::from_str(&line)?;
            let value = verify::shifted_wz::centered::combine(&zero, &one);
            println!("{}", serde_json::to_string(&value)?);
            continue;
        }
        let (task, steps): (Task, Vec<Step>) = serde_json::from_str(&line)?;
        let result = if std::env::args().nth(1).as_deref() == Some("sum") {
            verify::shifted_wz::centered::check_sum(&task, &steps)
        } else {
            task.check(&steps)
        };
        println!("{}", result.is_some());
    }
    Ok(())
}
