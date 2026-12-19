import Joins.G29
import Direct300.Search

namespace Direct300.S2829
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10235953275 10239402719 32926272648 32937917658

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2829
