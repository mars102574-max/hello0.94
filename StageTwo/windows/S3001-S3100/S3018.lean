import Joins.G31
import Direct300.Search

namespace Direct300.S3018
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10886947440 10890386887 35127179432 35138824438

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3018
