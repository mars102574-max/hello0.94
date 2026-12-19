import Joins.G80
import Direct300.Search

namespace Direct300.S7962
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27474761190 27478056926 92696299502 92707943454

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7962
