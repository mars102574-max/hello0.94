import Direct300.Schedule

namespace Direct300.S5554

def slice : Slice := ⟨19480231558, 19483579145, 64657669333, 64669313284, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209225 := by decide +kernel

def plan : Schedule 19480231558 19483579145 64657669333 64669313284 :=
  .leaf slice bounds.1

end Direct300.S5554
