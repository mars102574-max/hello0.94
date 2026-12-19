import Direct300.Schedule

namespace Direct300.S8363

def slice : Slice := ⟨28794948103, 28798236886, 97365523213, 97377167164, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205549 := by decide +kernel

def plan : Schedule 28794948103 28798236886 97365523213 97377167164 :=
  .leaf slice bounds.1

end Direct300.S8363
