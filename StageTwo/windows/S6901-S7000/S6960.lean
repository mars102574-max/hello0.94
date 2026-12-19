import Joins.G70
import Direct300.Search

namespace Direct300.S6960
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24163049715 24166364629 81029062199 81040706148

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6960
