import Direct300.Schedule

namespace Direct300.S8957

def slice : Slice := ⟨30745584793, 30748863914, 104282029160, 104293673110, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204946 := by decide +kernel

def plan : Schedule 30745584793 30748863914 104282029160 104293673110 :=
  .leaf slice bounds.1

end Direct300.S8957
