import Joins.G53
import Direct300.Search

namespace Direct300.S5287
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18585467361 18588822165 61548734841 61560378790

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5287
