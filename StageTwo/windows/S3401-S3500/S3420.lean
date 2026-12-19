import Direct300.Schedule

namespace Direct300.S3420

def slice : Slice := ⟨12265674825, 12269095104, 39808473221, 39820118228, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213768 := by decide +kernel

def plan : Schedule 12265674825 12269095104 39808473221 39820118228 :=
  .leaf slice bounds.1

end Direct300.S3420
