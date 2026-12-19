import Direct300.Schedule

namespace Direct300.S1315

def slice : Slice := ⟨4933217995, 4936790335, 15295728374, 15307373383, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223272 := by decide +kernel

def plan : Schedule 4933217995 4936790335 15295728374 15307373383 :=
  .leaf slice bounds.1

end Direct300.S1315
