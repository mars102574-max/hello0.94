import Direct300.Schedule

namespace Direct300.S9209

def slice : Slice := ⟨31571432585, 31574707815, 107216304412, 107227948360, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204702 := by decide +kernel

def plan : Schedule 31571432585 31574707815 107216304412 107227948360 :=
  .leaf slice bounds.1

end Direct300.S9209
