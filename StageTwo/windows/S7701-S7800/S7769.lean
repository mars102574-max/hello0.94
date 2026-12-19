import Direct300.Schedule

namespace Direct300.S7769

def slice : Slice := ⟨26838347944, 26841647162, 90449017268, 90460661216, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206202 := by decide +kernel

def plan : Schedule 26838347944 26841647162 90449017268 90460661216 :=
  .leaf slice bounds.1

end Direct300.S7769
