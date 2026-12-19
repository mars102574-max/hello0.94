import Direct300.Schedule

namespace Direct300.S7225

def slice : Slice := ⟨25040790963, 25044100527, 84114708790, 84126352740, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206848 := by decide +kernel

def plan : Schedule 25040790963 25044100527 84114708790 84126352740 :=
  .leaf slice bounds.1

end Direct300.S7225
