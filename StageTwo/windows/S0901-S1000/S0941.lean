import Direct300.Schedule

namespace Direct300.S0941

def slice : Slice := ⟨3588252918, 3591877566, 10943793920, 10955425887, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 226541 := by decide +kernel

def plan : Schedule 3588252918 3591877566 10943793920 10955425887 :=
  .leaf slice bounds.1

end Direct300.S0941
