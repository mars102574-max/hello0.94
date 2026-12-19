import Joins.G25
import Direct300.Search

namespace Direct300.S2433
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8865429938 8868902914 28314848913 28326493926

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2433
