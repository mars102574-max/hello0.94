import Direct300.Schedule

namespace Direct300.S2606

def slice : Slice := ⟨9465317875, 9468780092, 30329435547, 30341080554, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216389 := by decide +kernel

def plan : Schedule 9465317875 9468780092 30329435547 30341080554 :=
  .leaf slice bounds.1

end Direct300.S2606
