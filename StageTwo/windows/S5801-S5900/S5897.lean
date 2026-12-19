import Direct300.Schedule

namespace Direct300.S5897

def slice : Slice := ⟨20626943482, 20630282331, 68651543982, 68663187930, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208679 := by decide +kernel

def plan : Schedule 20626943482 20630282331 68651543982 68663187930 :=
  .leaf slice bounds.1

end Direct300.S5897
