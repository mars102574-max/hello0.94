import Direct300.Schedule

namespace Direct300.S1428

def slice : Slice := ⟨5336117301, 5339676006, 16611614437, 16623259447, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222420 := by decide +kernel

def plan : Schedule 5336117301 5339676006 16611614437 16623259447 :=
  .leaf slice bounds.1

end Direct300.S1428
