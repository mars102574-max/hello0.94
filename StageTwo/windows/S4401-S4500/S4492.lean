import Joins.G45
import Direct300.Search

namespace Direct300.S4492
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15909093072 15912471965 52291795064 52303439014

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4492
