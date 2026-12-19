import Direct300.Schedule

namespace Direct300.S7701

def slice : Slice := ⟨26613958071, 26617258539, 89657228707, 89668872657, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206280 := by decide +kernel

def plan : Schedule 26613958071 26617258539 89657228707 89668872657 :=
  .leaf slice bounds.1

end Direct300.S7701

namespace Direct300.S7702

def slice : Slice := ⟨26617258539, 26620558988, 89668872657, 89680516606, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206279 := by decide +kernel

def plan : Schedule 26617258539 26620558988 89668872657 89680516606 :=
  .leaf slice bounds.1

end Direct300.S7702

namespace Direct300.S7703

def slice : Slice := ⟨26620558988, 26623859419, 89680516606, 89692160556, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206277 := by decide +kernel

def plan : Schedule 26620558988 26623859419 89680516606 89692160556 :=
  .leaf slice bounds.1

end Direct300.S7703

namespace Direct300.S7704

def slice : Slice := ⟨26623859419, 26627159831, 89692160556, 89703804505, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206276 := by decide +kernel

def plan : Schedule 26623859419 26627159831 89692160556 89703804505 :=
  .leaf slice bounds.1

end Direct300.S7704

namespace Direct300.S7705

def slice : Slice := ⟨26627159831, 26630460225, 89703804505, 89715448455, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206275 := by decide +kernel

def plan : Schedule 26627159831 26630460225 89703804505 89715448455 :=
  .leaf slice bounds.1

end Direct300.S7705

namespace Direct300.S7706

def slice : Slice := ⟨26630460225, 26633760600, 89715448455, 89727092403, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206274 := by decide +kernel

def plan : Schedule 26630460225 26633760600 89715448455 89727092403 :=
  .leaf slice bounds.1

end Direct300.S7706

namespace Direct300.S7707

def slice : Slice := ⟨26633760600, 26637060957, 89727092403, 89738736353, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206273 := by decide +kernel

def plan : Schedule 26633760600 26637060957 89727092403 89738736353 :=
  .leaf slice bounds.1

end Direct300.S7707

namespace Direct300.S7708

def slice : Slice := ⟨26637060957, 26640361296, 89738736353, 89750380304, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206272 := by decide +kernel

def plan : Schedule 26637060957 26640361296 89738736353 89750380304 :=
  .leaf slice bounds.1

end Direct300.S7708

namespace Direct300.S7709

def slice : Slice := ⟨26640361296, 26643661616, 89750380304, 89762024254, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206270 := by decide +kernel

def plan : Schedule 26640361296 26643661616 89750380304 89762024254 :=
  .leaf slice bounds.1

end Direct300.S7709

namespace Direct300.S7710

def slice : Slice := ⟨26643661616, 26646961917, 89762024254, 89773668201, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206269 := by decide +kernel

def plan : Schedule 26643661616 26646961917 89762024254 89773668201 :=
  .leaf slice bounds.1

end Direct300.S7710

namespace Direct300.S7711

def slice : Slice := ⟨26646961917, 26650262200, 89773668201, 89785312150, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206268 := by decide +kernel

def plan : Schedule 26646961917 26650262200 89773668201 89785312150 :=
  .leaf slice bounds.1

end Direct300.S7711

namespace Direct300.S7712

def slice : Slice := ⟨26650262200, 26653562465, 89785312150, 89796956100, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206267 := by decide +kernel

def plan : Schedule 26650262200 26653562465 89785312150 89796956100 :=
  .leaf slice bounds.1

end Direct300.S7712

namespace Direct300.S7713

def slice : Slice := ⟨26653562465, 26656862711, 89796956100, 89808600049, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206266 := by decide +kernel

def plan : Schedule 26653562465 26656862711 89796956100 89808600049 :=
  .leaf slice bounds.1

end Direct300.S7713

namespace Direct300.S7714

def slice : Slice := ⟨26656862711, 26660162939, 89808600049, 89820243999, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206265 := by decide +kernel

def plan : Schedule 26656862711 26660162939 89808600049 89820243999 :=
  .leaf slice bounds.1

end Direct300.S7714

namespace Direct300.S7715

def slice : Slice := ⟨26660162939, 26663463149, 89820243999, 89831887950, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206264 := by decide +kernel

def plan : Schedule 26660162939 26663463149 89820243999 89831887950 :=
  .leaf slice bounds.1

end Direct300.S7715

namespace Direct300.S7716

def slice : Slice := ⟨26663463149, 26666763340, 89831887950, 89843531901, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206262 := by decide +kernel

def plan : Schedule 26663463149 26666763340 89831887950 89843531901 :=
  .leaf slice bounds.1

end Direct300.S7716

namespace Direct300.S7717

def slice : Slice := ⟨26666763340, 26670063512, 89843531901, 89855175848, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206261 := by decide +kernel

def plan : Schedule 26666763340 26670063512 89843531901 89855175848 :=
  .leaf slice bounds.1

end Direct300.S7717

namespace Direct300.S7718

def slice : Slice := ⟨26670063512, 26673363666, 89855175848, 89866819796, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206260 := by decide +kernel

def plan : Schedule 26670063512 26673363666 89855175848 89866819796 :=
  .leaf slice bounds.1

end Direct300.S7718

namespace Direct300.S7719

def slice : Slice := ⟨26673363666, 26676663802, 89866819796, 89878463747, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206259 := by decide +kernel

def plan : Schedule 26673363666 26676663802 89866819796 89878463747 :=
  .leaf slice bounds.1

end Direct300.S7719

namespace Direct300.S7720

def slice : Slice := ⟨26676663802, 26679963919, 89878463747, 89890107695, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206258 := by decide +kernel

def plan : Schedule 26676663802 26679963919 89878463747 89890107695 :=
  .leaf slice bounds.1

end Direct300.S7720

namespace Direct300.S7721

def slice : Slice := ⟨26679963919, 26683264018, 89890107695, 89901751644, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206257 := by decide +kernel

def plan : Schedule 26679963919 26683264018 89890107695 89901751644 :=
  .leaf slice bounds.1

end Direct300.S7721

namespace Direct300.S7722

def slice : Slice := ⟨26683264018, 26686564099, 89901751644, 89913395596, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206256 := by decide +kernel

def plan : Schedule 26683264018 26686564099 89901751644 89913395596 :=
  .leaf slice bounds.1

end Direct300.S7722

namespace Direct300.S7723

def slice : Slice := ⟨26686564099, 26689864161, 89913395596, 89925039545, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206254 := by decide +kernel

def plan : Schedule 26686564099 26689864161 89913395596 89925039545 :=
  .leaf slice bounds.1

end Direct300.S7723

namespace Direct300.S7724

def slice : Slice := ⟨26689864161, 26693164204, 89925039545, 89936683492, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206253 := by decide +kernel

def plan : Schedule 26689864161 26693164204 89925039545 89936683492 :=
  .leaf slice bounds.1

end Direct300.S7724

namespace Direct300.S7725

def slice : Slice := ⟨26693164204, 26696464230, 89936683492, 89948327444, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206252 := by decide +kernel

def plan : Schedule 26693164204 26696464230 89936683492 89948327444 :=
  .leaf slice bounds.1

end Direct300.S7725

namespace Direct300.S7726

def slice : Slice := ⟨26696464230, 26699764237, 89948327444, 89959971394, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206251 := by decide +kernel

def plan : Schedule 26696464230 26699764237 89948327444 89959971394 :=
  .leaf slice bounds.1

end Direct300.S7726

namespace Direct300.S7727

def slice : Slice := ⟨26699764237, 26703064225, 89959971394, 89971615341, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206250 := by decide +kernel

def plan : Schedule 26699764237 26703064225 89959971394 89971615341 :=
  .leaf slice bounds.1

end Direct300.S7727

namespace Direct300.S7728

def slice : Slice := ⟨26703064225, 26706364195, 89971615341, 89983259291, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206249 := by decide +kernel

def plan : Schedule 26703064225 26706364195 89971615341 89983259291 :=
  .leaf slice bounds.1

end Direct300.S7728

namespace Direct300.S7729

def slice : Slice := ⟨26706364195, 26709664147, 89983259291, 89994903241, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206247 := by decide +kernel

def plan : Schedule 26706364195 26709664147 89983259291 89994903241 :=
  .leaf slice bounds.1

end Direct300.S7729

namespace Direct300.S7730

def slice : Slice := ⟨26709664147, 26712964080, 89994903241, 90006547190, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206246 := by decide +kernel

def plan : Schedule 26709664147 26712964080 89994903241 90006547190 :=
  .leaf slice bounds.1

end Direct300.S7730

namespace Direct300.S7731

def slice : Slice := ⟨26712964080, 26716263995, 90006547190, 90018191139, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206245 := by decide +kernel

def plan : Schedule 26712964080 26716263995 90006547190 90018191139 :=
  .leaf slice bounds.1

end Direct300.S7731

namespace Direct300.S7732

def slice : Slice := ⟨26716263995, 26719563891, 90018191139, 90029835088, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206244 := by decide +kernel

def plan : Schedule 26716263995 26719563891 90018191139 90029835088 :=
  .leaf slice bounds.1

end Direct300.S7732

namespace Direct300.S7733

def slice : Slice := ⟨26719563891, 26722863770, 90029835088, 90041479040, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206243 := by decide +kernel

def plan : Schedule 26719563891 26722863770 90029835088 90041479040 :=
  .leaf slice bounds.1

end Direct300.S7733

namespace Direct300.S7734

def slice : Slice := ⟨26722863770, 26726163629, 90041479040, 90053122987, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206242 := by decide +kernel

def plan : Schedule 26722863770 26726163629 90041479040 90053122987 :=
  .leaf slice bounds.1

end Direct300.S7734

namespace Direct300.S7735

def slice : Slice := ⟨26726163629, 26729463471, 90053122987, 90064766937, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206241 := by decide +kernel

def plan : Schedule 26726163629 26729463471 90053122987 90064766937 :=
  .leaf slice bounds.1

end Direct300.S7735

namespace Direct300.S7736

def slice : Slice := ⟨26729463471, 26732763294, 90064766937, 90076410888, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206239 := by decide +kernel

def plan : Schedule 26729463471 26732763294 90064766937 90076410888 :=
  .leaf slice bounds.1

end Direct300.S7736

namespace Direct300.S7737

def slice : Slice := ⟨26732763294, 26736063098, 90076410888, 90088054834, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206238 := by decide +kernel

def plan : Schedule 26732763294 26736063098 90076410888 90088054834 :=
  .leaf slice bounds.1

end Direct300.S7737

namespace Direct300.S7738

def slice : Slice := ⟨26736063098, 26739362885, 90088054834, 90099698787, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206237 := by decide +kernel

def plan : Schedule 26736063098 26739362885 90088054834 90099698787 :=
  .leaf slice bounds.1

end Direct300.S7738

namespace Direct300.S7739

def slice : Slice := ⟨26739362885, 26742662653, 90099698787, 90111342736, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206236 := by decide +kernel

def plan : Schedule 26739362885 26742662653 90099698787 90111342736 :=
  .leaf slice bounds.1

end Direct300.S7739

namespace Direct300.S7740

def slice : Slice := ⟨26742662653, 26745962402, 90111342736, 90122986683, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206235 := by decide +kernel

def plan : Schedule 26742662653 26745962402 90111342736 90122986683 :=
  .leaf slice bounds.1

end Direct300.S7740

namespace Direct300.S7741

def slice : Slice := ⟨26745962402, 26749262133, 90122986683, 90134630633, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206234 := by decide +kernel

def plan : Schedule 26745962402 26749262133 90122986683 90134630633 :=
  .leaf slice bounds.1

end Direct300.S7741

namespace Direct300.S7742

def slice : Slice := ⟨26749262133, 26752561846, 90134630633, 90146274582, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206233 := by decide +kernel

def plan : Schedule 26749262133 26752561846 90134630633 90146274582 :=
  .leaf slice bounds.1

end Direct300.S7742

namespace Direct300.S7743

def slice : Slice := ⟨26752561846, 26755861541, 90146274582, 90157918534, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206231 := by decide +kernel

def plan : Schedule 26752561846 26755861541 90146274582 90157918534 :=
  .leaf slice bounds.1

end Direct300.S7743

namespace Direct300.S7744

def slice : Slice := ⟨26755861541, 26759161217, 90157918534, 90169562482, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206230 := by decide +kernel

def plan : Schedule 26755861541 26759161217 90157918534 90169562482 :=
  .leaf slice bounds.1

end Direct300.S7744

namespace Direct300.S7745

def slice : Slice := ⟨26759161217, 26762460874, 90169562482, 90181206429, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206229 := by decide +kernel

def plan : Schedule 26759161217 26762460874 90169562482 90181206429 :=
  .leaf slice bounds.1

end Direct300.S7745

namespace Direct300.S7746

def slice : Slice := ⟨26762460874, 26765760514, 90181206429, 90192850382, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206228 := by decide +kernel

def plan : Schedule 26762460874 26765760514 90181206429 90192850382 :=
  .leaf slice bounds.1

end Direct300.S7746

namespace Direct300.S7747

def slice : Slice := ⟨26765760514, 26769060135, 90192850382, 90204494330, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206227 := by decide +kernel

def plan : Schedule 26765760514 26769060135 90192850382 90204494330 :=
  .leaf slice bounds.1

end Direct300.S7747

namespace Direct300.S7748

def slice : Slice := ⟨26769060135, 26772359738, 90204494330, 90216138281, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206226 := by decide +kernel

def plan : Schedule 26769060135 26772359738 90204494330 90216138281 :=
  .leaf slice bounds.1

end Direct300.S7748

namespace Direct300.S7749

def slice : Slice := ⟨26772359738, 26775659322, 90216138281, 90227782229, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206224 := by decide +kernel

def plan : Schedule 26772359738 26775659322 90216138281 90227782229 :=
  .leaf slice bounds.1

end Direct300.S7749

namespace Direct300.S7750

def slice : Slice := ⟨26775659322, 26778958888, 90227782229, 90239426178, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206223 := by decide +kernel

def plan : Schedule 26775659322 26778958888 90227782229 90239426178 :=
  .leaf slice bounds.1

end Direct300.S7750

namespace Direct300.S7751

def slice : Slice := ⟨26778958888, 26782258436, 90239426178, 90251070128, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206222 := by decide +kernel

def plan : Schedule 26778958888 26782258436 90239426178 90251070128 :=
  .leaf slice bounds.1

end Direct300.S7751

namespace Direct300.S7752

def slice : Slice := ⟨26782258436, 26785557965, 90251070128, 90262714077, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206221 := by decide +kernel

def plan : Schedule 26782258436 26785557965 90251070128 90262714077 :=
  .leaf slice bounds.1

end Direct300.S7752

namespace Direct300.S7753

def slice : Slice := ⟨26785557965, 26788857476, 90262714077, 90274358026, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206220 := by decide +kernel

def plan : Schedule 26785557965 26788857476 90262714077 90274358026 :=
  .leaf slice bounds.1

end Direct300.S7753

namespace Direct300.S7754

def slice : Slice := ⟨26788857476, 26792156969, 90274358026, 90286001976, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206219 := by decide +kernel

def plan : Schedule 26788857476 26792156969 90274358026 90286001976 :=
  .leaf slice bounds.1

end Direct300.S7754

namespace Direct300.S7755

def slice : Slice := ⟨26792156969, 26795456443, 90286001976, 90297645925, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206218 := by decide +kernel

def plan : Schedule 26792156969 26795456443 90286001976 90297645925 :=
  .leaf slice bounds.1

end Direct300.S7755

namespace Direct300.S7756

def slice : Slice := ⟨26795456443, 26798755899, 90297645925, 90309289874, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206216 := by decide +kernel

def plan : Schedule 26795456443 26798755899 90297645925 90309289874 :=
  .leaf slice bounds.1

end Direct300.S7756

namespace Direct300.S7757

def slice : Slice := ⟨26798755899, 26802055337, 90309289874, 90320933824, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206215 := by decide +kernel

def plan : Schedule 26798755899 26802055337 90309289874 90320933824 :=
  .leaf slice bounds.1

end Direct300.S7757

namespace Direct300.S7758

def slice : Slice := ⟨26802055337, 26805354757, 90320933824, 90332577775, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206214 := by decide +kernel

def plan : Schedule 26802055337 26805354757 90320933824 90332577775 :=
  .leaf slice bounds.1

end Direct300.S7758

namespace Direct300.S7759

def slice : Slice := ⟨26805354757, 26808654158, 90332577775, 90344221724, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206213 := by decide +kernel

def plan : Schedule 26805354757 26808654158 90332577775 90344221724 :=
  .leaf slice bounds.1

end Direct300.S7759

namespace Direct300.S7760

def slice : Slice := ⟨26808654158, 26811953540, 90344221724, 90355865671, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206212 := by decide +kernel

def plan : Schedule 26808654158 26811953540 90344221724 90355865671 :=
  .leaf slice bounds.1

end Direct300.S7760

namespace Direct300.S7761

def slice : Slice := ⟨26811953540, 26815252905, 90355865671, 90367509622, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206211 := by decide +kernel

def plan : Schedule 26811953540 26815252905 90355865671 90367509622 :=
  .leaf slice bounds.1

end Direct300.S7761

namespace Direct300.S7762

def slice : Slice := ⟨26815252905, 26818552251, 90367509622, 90379153571, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206210 := by decide +kernel

def plan : Schedule 26815252905 26818552251 90367509622 90379153571 :=
  .leaf slice bounds.1

end Direct300.S7762

namespace Direct300.S7763

def slice : Slice := ⟨26818552251, 26821851579, 90379153571, 90390797521, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206208 := by decide +kernel

def plan : Schedule 26818552251 26821851579 90379153571 90390797521 :=
  .leaf slice bounds.1

end Direct300.S7763

namespace Direct300.S7764

def slice : Slice := ⟨26821851579, 26825150889, 90390797521, 90402441472, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206207 := by decide +kernel

def plan : Schedule 26821851579 26825150889 90390797521 90402441472 :=
  .leaf slice bounds.1

end Direct300.S7764

namespace Direct300.S7765

def slice : Slice := ⟨26825150889, 26828450180, 90402441472, 90414085420, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206206 := by decide +kernel

def plan : Schedule 26825150889 26828450180 90402441472 90414085420 :=
  .leaf slice bounds.1

end Direct300.S7765

namespace Direct300.S7766

def slice : Slice := ⟨26828450180, 26831749453, 90414085420, 90425729370, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206205 := by decide +kernel

def plan : Schedule 26828450180 26831749453 90414085420 90425729370 :=
  .leaf slice bounds.1

end Direct300.S7766

namespace Direct300.S7767

def slice : Slice := ⟨26831749453, 26835048708, 90425729370, 90437373320, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206204 := by decide +kernel

def plan : Schedule 26831749453 26835048708 90425729370 90437373320 :=
  .leaf slice bounds.1

end Direct300.S7767

namespace Direct300.S7768

def slice : Slice := ⟨26835048708, 26838347944, 90437373320, 90449017268, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206203 := by decide +kernel

def plan : Schedule 26835048708 26838347944 90437373320 90449017268 :=
  .leaf slice bounds.1

end Direct300.S7768

namespace Direct300.S7769

def slice : Slice := ⟨26838347944, 26841647162, 90449017268, 90460661216, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206202 := by decide +kernel

def plan : Schedule 26838347944 26841647162 90449017268 90460661216 :=
  .leaf slice bounds.1

end Direct300.S7769

namespace Direct300.S7770

def slice : Slice := ⟨26841647162, 26844946362, 90460661216, 90472305168, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206200 := by decide +kernel

def plan : Schedule 26841647162 26844946362 90460661216 90472305168 :=
  .leaf slice bounds.1

end Direct300.S7770

namespace Direct300.S7771

def slice : Slice := ⟨26844946362, 26848245543, 90472305168, 90483949114, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206199 := by decide +kernel

def plan : Schedule 26844946362 26848245543 90472305168 90483949114 :=
  .leaf slice bounds.1

end Direct300.S7771

namespace Direct300.S7772

def slice : Slice := ⟨26848245543, 26851544707, 90483949114, 90495593067, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206198 := by decide +kernel

def plan : Schedule 26848245543 26851544707 90483949114 90495593067 :=
  .leaf slice bounds.1

end Direct300.S7772

namespace Direct300.S7773

def slice : Slice := ⟨26851544707, 26854843852, 90495593067, 90507237016, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206197 := by decide +kernel

def plan : Schedule 26851544707 26854843852 90495593067 90507237016 :=
  .leaf slice bounds.1

end Direct300.S7773

namespace Direct300.S7774

def slice : Slice := ⟨26854843852, 26858142978, 90507237016, 90518880963, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206196 := by decide +kernel

def plan : Schedule 26854843852 26858142978 90507237016 90518880963 :=
  .leaf slice bounds.1

end Direct300.S7774

namespace Direct300.S7775

def slice : Slice := ⟨26858142978, 26861442087, 90518880963, 90530524915, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206195 := by decide +kernel

def plan : Schedule 26858142978 26861442087 90518880963 90530524915 :=
  .leaf slice bounds.1

end Direct300.S7775

namespace Direct300.S7776

def slice : Slice := ⟨26861442087, 26864741177, 90530524915, 90542168864, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206194 := by decide +kernel

def plan : Schedule 26861442087 26864741177 90530524915 90542168864 :=
  .leaf slice bounds.1

end Direct300.S7776

namespace Direct300.S7777

def slice : Slice := ⟨26864741177, 26868040249, 90542168864, 90553812814, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206192 := by decide +kernel

def plan : Schedule 26864741177 26868040249 90542168864 90553812814 :=
  .leaf slice bounds.1

end Direct300.S7777

namespace Direct300.S7778

def slice : Slice := ⟨26868040249, 26871339302, 90553812814, 90565456761, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206191 := by decide +kernel

def plan : Schedule 26868040249 26871339302 90553812814 90565456761 :=
  .leaf slice bounds.1

end Direct300.S7778

namespace Direct300.S7779

def slice : Slice := ⟨26871339302, 26874638338, 90565456761, 90577100711, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206190 := by decide +kernel

def plan : Schedule 26871339302 26874638338 90565456761 90577100711 :=
  .leaf slice bounds.1

end Direct300.S7779

namespace Direct300.S7780

def slice : Slice := ⟨26874638338, 26877937355, 90577100711, 90588744661, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206189 := by decide +kernel

def plan : Schedule 26874638338 26877937355 90577100711 90588744661 :=
  .leaf slice bounds.1

end Direct300.S7780

namespace Direct300.S7781

def slice : Slice := ⟨26877937355, 26881236354, 90588744661, 90600388611, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206188 := by decide +kernel

def plan : Schedule 26877937355 26881236354 90588744661 90600388611 :=
  .leaf slice bounds.1

end Direct300.S7781

namespace Direct300.S7782

def slice : Slice := ⟨26881236354, 26884535334, 90600388611, 90612032559, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206187 := by decide +kernel

def plan : Schedule 26881236354 26884535334 90600388611 90612032559 :=
  .leaf slice bounds.1

end Direct300.S7782

namespace Direct300.S7783

def slice : Slice := ⟨26884535334, 26887834297, 90612032559, 90623676510, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206186 := by decide +kernel

def plan : Schedule 26884535334 26887834297 90612032559 90623676510 :=
  .leaf slice bounds.1

end Direct300.S7783

namespace Direct300.S7784

def slice : Slice := ⟨26887834297, 26891133241, 90623676510, 90635320460, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206184 := by decide +kernel

def plan : Schedule 26887834297 26891133241 90623676510 90635320460 :=
  .leaf slice bounds.1

end Direct300.S7784

namespace Direct300.S7785

def slice : Slice := ⟨26891133241, 26894432166, 90635320460, 90646964406, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206183 := by decide +kernel

def plan : Schedule 26891133241 26894432166 90635320460 90646964406 :=
  .leaf slice bounds.1

end Direct300.S7785

namespace Direct300.S7786

def slice : Slice := ⟨26894432166, 26897731074, 90646964406, 90658608357, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206182 := by decide +kernel

def plan : Schedule 26894432166 26897731074 90646964406 90658608357 :=
  .leaf slice bounds.1

end Direct300.S7786

namespace Direct300.S7787

def slice : Slice := ⟨26897731074, 26901029963, 90658608357, 90670252306, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206181 := by decide +kernel

def plan : Schedule 26897731074 26901029963 90658608357 90670252306 :=
  .leaf slice bounds.1

end Direct300.S7787

namespace Direct300.S7788

def slice : Slice := ⟨26901029963, 26904328834, 90670252306, 90681896255, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206180 := by decide +kernel

def plan : Schedule 26901029963 26904328834 90670252306 90681896255 :=
  .leaf slice bounds.1

end Direct300.S7788

namespace Direct300.S7789

def slice : Slice := ⟨26904328834, 26907627687, 90681896255, 90693540205, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206179 := by decide +kernel

def plan : Schedule 26904328834 26907627687 90681896255 90693540205 :=
  .leaf slice bounds.1

end Direct300.S7789

namespace Direct300.S7790

def slice : Slice := ⟨26907627687, 26910926522, 90693540205, 90705184155, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206178 := by decide +kernel

def plan : Schedule 26907627687 26910926522 90693540205 90705184155 :=
  .leaf slice bounds.1

end Direct300.S7790

namespace Direct300.S7791

def slice : Slice := ⟨26910926522, 26914225338, 90705184155, 90716828103, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206176 := by decide +kernel

def plan : Schedule 26910926522 26914225338 90705184155 90716828103 :=
  .leaf slice bounds.1

end Direct300.S7791

namespace Direct300.S7792

def slice : Slice := ⟨26914225338, 26917524136, 90716828103, 90728472052, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206175 := by decide +kernel

def plan : Schedule 26914225338 26917524136 90716828103 90728472052 :=
  .leaf slice bounds.1

end Direct300.S7792

namespace Direct300.S7793

def slice : Slice := ⟨26917524136, 26920822916, 90728472052, 90740116001, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206174 := by decide +kernel

def plan : Schedule 26917524136 26920822916 90728472052 90740116001 :=
  .leaf slice bounds.1

end Direct300.S7793

namespace Direct300.S7794

def slice : Slice := ⟨26920822916, 26924121678, 90740116001, 90751759952, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206173 := by decide +kernel

def plan : Schedule 26920822916 26924121678 90740116001 90751759952 :=
  .leaf slice bounds.1

end Direct300.S7794

namespace Direct300.S7795

def slice : Slice := ⟨26924121678, 26927420421, 90751759952, 90763403900, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206172 := by decide +kernel

def plan : Schedule 26924121678 26927420421 90751759952 90763403900 :=
  .leaf slice bounds.1

end Direct300.S7795

namespace Direct300.S7796

def slice : Slice := ⟨26927420421, 26930719147, 90763403900, 90775047852, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206171 := by decide +kernel

def plan : Schedule 26927420421 26930719147 90763403900 90775047852 :=
  .leaf slice bounds.1

end Direct300.S7796

namespace Direct300.S7797

def slice : Slice := ⟨26930719147, 26934017854, 90775047852, 90786691802, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206170 := by decide +kernel

def plan : Schedule 26930719147 26934017854 90775047852 90786691802 :=
  .leaf slice bounds.1

end Direct300.S7797

namespace Direct300.S7798

def slice : Slice := ⟨26934017854, 26937316543, 90786691802, 90798335752, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206169 := by decide +kernel

def plan : Schedule 26934017854 26937316543 90786691802 90798335752 :=
  .leaf slice bounds.1

end Direct300.S7798

namespace Direct300.S7799

def slice : Slice := ⟨26937316543, 26940615213, 90798335752, 90809979699, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206167 := by decide +kernel

def plan : Schedule 26937316543 26940615213 90798335752 90809979699 :=
  .leaf slice bounds.1

end Direct300.S7799

namespace Direct300.S7800

def slice : Slice := ⟨26940615213, 26943913866, 90809979699, 90821623650, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206166 := by decide +kernel

def plan : Schedule 26940615213 26943913866 90809979699 90821623650 :=
  .leaf slice bounds.1

end Direct300.S7800

namespace Direct300.G78

def b19 : Schedule 26613958071 26943913866 89657228707 90821623650 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S7701.plan
              (.join S7702.plan S7703.plan))
            (.join
              S7704.plan
              (.join S7705.plan S7706.plan)))
          (.join
            (.join
              S7707.plan
              (.join S7708.plan S7709.plan))
            (.join
              S7710.plan
              (.join S7711.plan S7712.plan))))
        (.join
          (.join
            (.join
              S7713.plan
              (.join S7714.plan S7715.plan))
            (.join
              S7716.plan
              (.join S7717.plan S7718.plan)))
          (.join
            (.join
              S7719.plan
              (.join S7720.plan S7721.plan))
            (.join
              (.join S7722.plan S7723.plan)
              (.join S7724.plan S7725.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7726.plan
              (.join S7727.plan S7728.plan))
            (.join
              S7729.plan
              (.join S7730.plan S7731.plan)))
          (.join
            (.join
              S7732.plan
              (.join S7733.plan S7734.plan))
            (.join
              S7735.plan
              (.join S7736.plan S7737.plan))))
        (.join
          (.join
            (.join
              S7738.plan
              (.join S7739.plan S7740.plan))
            (.join
              S7741.plan
              (.join S7742.plan S7743.plan)))
          (.join
            (.join
              S7744.plan
              (.join S7745.plan S7746.plan))
            (.join
              (.join S7747.plan S7748.plan)
              (.join S7749.plan S7750.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S7751.plan
              (.join S7752.plan S7753.plan))
            (.join
              S7754.plan
              (.join S7755.plan S7756.plan)))
          (.join
            (.join
              S7757.plan
              (.join S7758.plan S7759.plan))
            (.join
              S7760.plan
              (.join S7761.plan S7762.plan))))
        (.join
          (.join
            (.join
              S7763.plan
              (.join S7764.plan S7765.plan))
            (.join
              S7766.plan
              (.join S7767.plan S7768.plan)))
          (.join
            (.join
              S7769.plan
              (.join S7770.plan S7771.plan))
            (.join
              (.join S7772.plan S7773.plan)
              (.join S7774.plan S7775.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7776.plan
              (.join S7777.plan S7778.plan))
            (.join
              S7779.plan
              (.join S7780.plan S7781.plan)))
          (.join
            (.join
              S7782.plan
              (.join S7783.plan S7784.plan))
            (.join
              S7785.plan
              (.join S7786.plan S7787.plan))))
        (.join
          (.join
            (.join
              S7788.plan
              (.join S7789.plan S7790.plan))
            (.join
              S7791.plan
              (.join S7792.plan S7793.plan)))
          (.join
            (.join
              S7794.plan
              (.join S7795.plan S7796.plan))
            (.join
              (.join S7797.plan S7798.plan)
              (.join S7799.plan S7800.plan)))))))

end Direct300.G78
