import Direct300.Schedule

namespace Direct300.S0452

def slice : Slice := ⟨1788248689, 1792002903, 5255760777, 5267392746, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 234639 := by decide +kernel

def plan : Schedule 1788248689 1792002903 5255760777 5267392746 :=
  .leaf slice bounds.1

end Direct300.S0452
