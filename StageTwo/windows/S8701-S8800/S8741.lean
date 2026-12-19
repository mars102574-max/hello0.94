import Direct300.Schedule

namespace Direct300.S8741

def slice : Slice := ⟨30036924018, 30040206570, 101766936090, 101778580039, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205160 := by decide +kernel

def plan : Schedule 30036924018 30040206570 101766936090 101778580039 :=
  .leaf slice bounds.1

end Direct300.S8741
