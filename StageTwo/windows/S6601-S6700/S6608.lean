import Joins.G67
import Direct300.Search

namespace Direct300.S6608
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22994895730 22998218103 76930392006 76942035956

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6608
