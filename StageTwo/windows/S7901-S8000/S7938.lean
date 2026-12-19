import Joins.G80
import Direct300.Search

namespace Direct300.S7938
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27395658197 27398954360 92416844718 92428488667

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7938
