import Direct300.Schedule

namespace Direct300.S1222

def slice : Slice := ⟨4600423658, 4604008216, 14212742498, 14224387505, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 224035 := by decide +kernel

def plan : Schedule 4600423658 4604008216 14212742498 14224387505 :=
  .leaf slice bounds.1

end Direct300.S1222
