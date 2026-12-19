import Direct300.Schedule

namespace Direct300.S2162

def slice : Slice := ⟨7921771635, 7925263259, 25159051358, 25170696370, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 218227 := by decide +kernel

def plan : Schedule 7921771635 7925263259 25159051358 25170696370 :=
  .leaf slice bounds.1

end Direct300.S2162
