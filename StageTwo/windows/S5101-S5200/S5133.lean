import Joins.G52
import Direct300.Search

namespace Direct300.S5133
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18068492608 18071851757 59755566633 59767210583

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5133
