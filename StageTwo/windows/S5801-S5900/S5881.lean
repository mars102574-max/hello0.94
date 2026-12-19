import Joins.G59
import Direct300.Search

namespace Direct300.S5881
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20573518536 20576857780 68465240791 68476884739

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5881
