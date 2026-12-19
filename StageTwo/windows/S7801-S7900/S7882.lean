import Direct300.Schedule

namespace Direct300.S7882

def slice : Slice := ⟨27211044463, 27214341631, 91764783550, 91776427500, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206073 := by decide +kernel

def plan : Schedule 27211044463 27214341631 91764783550 91776427500 :=
  .leaf slice bounds.1

end Direct300.S7882
