import Direct300.Schedule

namespace Direct300.S8713

def slice : Slice := ⟨29945006024, 29948289027, 101440905507, 101452549455, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205188 := by decide +kernel

def plan : Schedule 29945006024 29948289027 101440905507 101452549455 :=
  .leaf slice bounds.1

end Direct300.S8713
