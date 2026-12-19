import Direct300.Schedule

namespace Direct300.S2603

def slice : Slice := ⟨9454930863, 9458393260, 30294500517, 30306145526, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216400 := by decide +kernel

def plan : Schedule 9454930863 9458393260 30294500517 30306145526 :=
  .leaf slice bounds.1

end Direct300.S2603
