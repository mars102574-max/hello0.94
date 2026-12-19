import Joins.G41
import Direct300.Search

namespace Direct300.S4009
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14272942268 14276338489 46667383773 46679028783

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4009
