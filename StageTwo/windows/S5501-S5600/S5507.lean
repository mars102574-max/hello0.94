import Joins.G56
import Direct300.Search

namespace Direct300.S5507
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19322865195 19326214024 64110403712 64122047660

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5507
