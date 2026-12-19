import Joins.G36
import Direct300.Search

namespace Direct300.S3531
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12645056811 12648472228 41101069267 41112714277

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3531
