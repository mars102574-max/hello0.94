import Direct300.Schedule

namespace Direct300.S1027

def slice : Slice := ⟨3899330295, 3902940067, 11944143307, 11955775275, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225611 := by decide +kernel

def plan : Schedule 3899330295 3902940067 11944143307 11955775275 :=
  .leaf slice bounds.1

end Direct300.S1027
