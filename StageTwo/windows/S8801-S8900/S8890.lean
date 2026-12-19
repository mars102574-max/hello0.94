import Joins.G89
import Direct300.Search

namespace Direct300.S8890
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30525847867 30529128043 103501884550 103513528500

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8890
