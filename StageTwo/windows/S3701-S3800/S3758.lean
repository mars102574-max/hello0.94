import Joins.G38
import Direct300.Search

namespace Direct300.S3758
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13419276788 13422682757 43744486409 43756131416

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3758
