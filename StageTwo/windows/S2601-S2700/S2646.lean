import Direct300.Schedule

namespace Direct300.S2646

def slice : Slice := ⟨9603760090, 9607219931, 30795235922, 30806880933, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216241 := by decide +kernel

def plan : Schedule 9603760090 9607219931 30795235922 30806880933 :=
  .leaf slice bounds.1

end Direct300.S2646
