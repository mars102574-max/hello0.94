import Direct300.Schedule

namespace Direct300.S0472

def slice : Slice := ⟨1863257314, 1867003630, 5488400167, 5500032138, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 234145 := by decide +kernel

def plan : Schedule 1863257314 1867003630 5488400167 5500032138 :=
  .leaf slice bounds.1

end Direct300.S0472
