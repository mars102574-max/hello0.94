import Joins.G25
import Direct300.Search

namespace Direct300.S2421
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8823749191 8827222943 28175108802 28186753811

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2421
