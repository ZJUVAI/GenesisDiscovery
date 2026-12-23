//! Isolate all real boundaries with rational cuts. Replay before returning.
use num_rational::BigRational as Q;
use verify::{
    Problem,
    partition::{Partition, Verdict, boundary},
};
pub fn decide(problem: &Problem) -> Option<(Partition, Verdict)> {
    let mut cert = Partition(vec![]);
    if let Some(chain) = boundary(problem)? {
        let r = chain.radius();
        let mut work = vec![(-&r, r, chain.total()?)];
        for _ in 0..2048 {
            let Some((a, b, n)) = work.pop() else { break };
            if n == 0 {
                continue;
            }
            if n == 1 {
                cert.0.push((a, b));
                continue;
            }
            let (m, k) = (2..=27).find_map(|j| {
                let m = &a + (&b - &a) / Q::from_integer(j.into());
                let k = chain.count(&a, &m)?;
                Some((m, k))
            })?;
            work.push((m.clone(), b, n.checked_sub(k)?));
            work.push((a, m, k));
        }
        if !work.is_empty() {
            return None;
        }
    }
    let result = cert.check(problem)?;
    Some((cert, result))
}
