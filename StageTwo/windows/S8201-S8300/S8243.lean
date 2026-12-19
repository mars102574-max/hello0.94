import Direct300.Schedule

namespace Direct300.S8243

def slice : Slice := ⟨28400170974, 28403461799, 95968249286, 95979893237, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205677 := by decide +kernel

def plan : Schedule 28400170974 28403461799 95968249286 95979893237 :=
  .leaf slice bounds.1

end Direct300.S8243
