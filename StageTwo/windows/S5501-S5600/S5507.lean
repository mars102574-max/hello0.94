import Direct300.Schedule

namespace Direct300.S5507

def slice : Slice := ⟨19322865195, 19326214024, 64110403712, 64122047660, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209302 := by decide +kernel

def plan : Schedule 19322865195 19326214024 64110403712 64122047660 :=
  .leaf slice bounds.1

end Direct300.S5507
