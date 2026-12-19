import Joins.G36
import Direct300.Search

namespace Direct300.S3532
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12648472228 12651887601 41112714277 41124359285

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3532
