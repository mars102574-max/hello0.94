import Direct300.Schedule

namespace Direct300.S8958

def slice : Slice := ⟨30748863914, 30752143020, 104293673110, 104305317061, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204945 := by decide +kernel

def plan : Schedule 30748863914 30752143020 104293673110 104305317061 :=
  .leaf slice bounds.1

end Direct300.S8958
