import Direct300.Schedule

namespace Direct300.S2645

def slice : Slice := ⟨9600300191, 9603760090, 30783590915, 30795235922, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216244 := by decide +kernel

def plan : Schedule 9600300191 9603760090 30783590915 30795235922 :=
  .leaf slice bounds.1

end Direct300.S2645
