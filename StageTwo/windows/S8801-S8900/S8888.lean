import Direct300.Schedule

namespace Direct300.S8888

def slice : Slice := ⟨30519287469, 30522567676, 103478596654, 103490240602, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205013 := by decide +kernel

def plan : Schedule 30519287469 30522567676 103478596654 103490240602 :=
  .leaf slice bounds.1

end Direct300.S8888
