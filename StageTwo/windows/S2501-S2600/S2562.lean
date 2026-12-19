import Direct300.Schedule

namespace Direct300.S2562

def slice : Slice := ⟨9312920626, 9316385505, 29817055129, 29828700142, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 216555 := by decide +kernel

def plan : Schedule 9312920626 9316385505 29817055129 29828700142 :=
  .leaf slice bounds.1

end Direct300.S2562
