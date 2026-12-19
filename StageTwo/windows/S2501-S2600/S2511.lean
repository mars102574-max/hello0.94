import Direct300.Schedule

namespace Direct300.S2511

def slice : Slice := ⟨9136130317, 9139598342, 29223159651, 29234804660, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216752 := by decide +kernel

def plan : Schedule 9136130317 9139598342 29223159651 29234804660 :=
  .leaf slice bounds.1

end Direct300.S2511
