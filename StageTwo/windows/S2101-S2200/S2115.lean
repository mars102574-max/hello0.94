import Direct300.Schedule

namespace Direct300.S2115

def slice : Slice := ⟨7757581840, 7761076956, 24611735917, 24623380926, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218445 := by decide +kernel

def plan : Schedule 7757581840 7761076956 24611735917 24623380926 :=
  .leaf slice bounds.1

end Direct300.S2115
